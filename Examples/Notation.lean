import Rizzo.Util.Combinators

/-!
Regression checks of the notation of `Rizzo/Util/Notation.lean`: the exact de Bruijn
translation of each construct, and the values `[rzv| …]` build.
-/

open RizzoNotation

----------------------------------------------------------------------
-- Regression checks: the exact de Bruijn translation of each construct.
----------------------------------------------------------------------

section
open Term Typ

-- `λ`, and bound-variable juxtaposition is object application
example : [rz| λ x . x ] = lam (var 0) := rfl
example : [rz| λ f x . f x ] = lam (lam (app (var 1) (var 0))) := rfl
example : [rz| λ f x y . f x y ] = lam (lam (lam (app (app (var 2) (var 1)) (var 0)))) := rfl

-- free-headed juxtaposition is meta (Lean) application
example : [rz| λ s . head s ] = lam (head (var 0)) := rfl

-- the explicit applicative operators
example : [rz| λ a b . a ⬝ b ] = lam (lam (app (var 1) (var 0))) := rfl
example : [rz| λ a b . a ⊛ b ] = lam (lam (appA (var 1) (var 0))) := rfl
example : [rz| λ a b . a ⧁ b ] = lam (lam (appE (var 1) (var 0))) := rfl

-- signal cons carries the element type
example : [rz| λ h t . h ::{𝟭} t ] = lam (lam (sig 𝟭 (var 1) (var 0))) := rfl

-- `cons`/`newchan`: plain arguments are meta-applied
example : [rz| λ t . cons {𝟭} t ] = lam (Term.cons 𝟭 (var 0)) := rfl
example : [rz| λ t . cons {𝟭 ⨁ 𝟭} (in2 t) ] = lam (Term.cons (𝟭 ⨁ 𝟭) (Term.in2 (var 0))) := rfl
example : [rz| newchan {𝟭} ] = Term.newchan 𝟭 := rfl
example : [rz| λ x . (newchan {𝟭}, x) ] = lam (pair (Term.newchan 𝟭) (var 0)) := rfl

-- `fix` binds the recursor without an extra `lam`
example : [rz| fix r . λ x . r x ] = Term.fix (lam (app (var 1) (var 0))) := rfl

-- `let`
example : [rz| λ a . let x = a in x ] = lam (letIn (var 0) (var 0)) := rfl

-- `recur`: the step binds the unfolded value, no `lam`
example : [rz| λ a . recur {𝟭 ⨁ α₀} {𝟭} (p . p) a ]
    = lam (Term.recur (𝟭 ⨁ α₀) 𝟭 (var 0) (var 0)) := rfl
-- … and destructures it with a pattern, as a `case` branch does
example : [rz| λ a . recur {𝟭 ⨂ α₀} {𝟭} ((x, r) . r) a ]
    = [rz| λ a . recur {𝟭 ⨂ α₀} {𝟭} (p . let x = pr1 p in let r = pr2 p in r) a ] := rfl

-- `case`: branches bind the injection payloads; labels work in either order
example : [rz| case unit of in1 x . x | in2 y . y ] = Term.case unit (var 0) (var 0) := rfl
example : [rz| case unit of in2 y . unit | in1 x . x ] = Term.case unit (var 0) unit := rfl

-- pattern binders, in `λ` and `case` branches
example : [rz| λ (x :: xs) . pair x xs ]
        = [rz| λ s . let x = head s in let xs = tail s in pair x xs ] := rfl
example : [rz| λ (x , y) . pair x y ]
        = [rz| λ s . let x = pr1 s in let y = pr2 s in pair x y ] := rfl
example : [rz| λ f (x :: xs) . pair (f x) xs ]
        = [rz| λ f s . let x = head s in let xs = tail s in pair (f x) xs ] := rfl
example : [rz| case unit of in1 (x :: xs) . pair x xs | in2 y . y ]
        = [rz| case unit of in1 s . let x = head s in let xs = tail s in pair x xs | in2 y . y ] := rfl
-- patterns nest, are n-ary, and work in a destructuring `let` (off a variable)
example : [rz| λ ((a :: b) :: c) . pair a (pair b c) ]
        = [rz| λ s . let a = head (head s) in let b = tail (head s) in let c = tail s in pair a (pair b c) ] := rfl
example : [rz| λ (a, b, c) . pair a (pair b c) ]
        = [rz| λ s . let a = pr1 s in let b = pr1 (pr2 s) in let c = pr2 (pr2 s) in pair a (pair b c) ] := rfl
example : [rz| λ s . let (x :: xs) = s in pair x xs ]
        = [rz| λ s . let x = head s in let xs = tail s in pair x xs ] := rfl

-- `select`-result matching: leaves are projections, no `let`s
example : [rz| λ s . case s of left x . x | right y . y | both u v . pair u v ]
        = [rz| λ s . case s of in1 q . (case q of in1 x . x | in2 y . y)
                             | in2 w . pair (pr1 w) (pr2 w) ] := rfl
-- … the leaves of nested patterns too, in every branch, and under binders
example : [rz| λ s . case s of left (x :: xs) . (x, xs) | right y . y
                             | both (a :: as) (_, b) . (a, as, b) ]
        = [rz| λ s . case s of in1 q . (case q of in1 z . (head z, tail z) | in2 y . y)
                             | in2 w . (head (pr1 w), tail (pr1 w), pr2 (pr2 w)) ] := rfl
example : [rz| λ s . case s of left x . x | right y . y | both u v . λ z . (u, z, v) ]
        = lam (Term.case (var 0) (Term.case (var 0) (var 0) (var 0))
            (lam (pair (pr1 (var 1)) (pair (var 0) (pr2 (var 1)))))) := rfl
-- an inner binder of the name shadows the leaf, a later leaf an earlier one
example : [rz| λ s . case s of left x . x | right y . y | both u v . λ u . u ]
        = [rz| λ s . case s of left x . x | right y . y | both _ _ . λ u . u ] := rfl
example : [rz| λ s . case s of left x . x | right y . y | both u u . u ]
        = [rz| λ s . case s of left x . x | right y . y | both _ v . v ] := rfl
-- a leaf is applied as a bound variable is, and destructured by a `let` off it
example : [rz| λ s . case s of left x . x | right y . y | both f u . f u ]
        = [rz| λ s . case s of in1 q . (case q of in1 x . x | in2 y . y)
                             | in2 w . (pr1 w) (pr2 w) ] := rfl

-- `if` is `case` on `Bool`
example : [rz| λ x . if x then just x else nothing ]
        = [rz| λ x . case x of in1 _ . just x | in2 _ . nothing ] := rfl

-- the constructors of a `select` result
example : [rz| λ x . left x ] = lam (in1 (in1 (var 0))) := rfl
example : [rz| λ x . right x ] = lam (in1 (in2 (var 0))) := rfl
example : [rz| λ x y . both x y ] = lam (lam (in2 (pair (var 1) (var 0)))) := rfl
-- … unless `left`, `right`, `both` are bound
example : [rz| λ left x . left x ] = lam (lam (app (var 1) (var 0))) := rfl

-- `just`/`nothing` patterns are the `in1`/`in2` cases of a `Maybe`
example : [rz| λ m f . case m of just a . just (f a) | nothing . nothing ]
        = [rz| λ m f . case m of in1 a . just (f a) | in2 _ . nothing ] := rfl
example : [rz| λ m . case m of just (a, b) . (b, a) | nothing . nothing ]
        = [rz| λ m . case m of in1 p . (pr2 p, pr1 p) | in2 _ . nothing ] := rfl

-- `true`/`false` are the constants of `Bool`, and `&&` is the `if` with `false`
example : [rz| (true, false) ] = pair (in1 unit) (in2 unit) := rfl
example : [rz| λ a b . a && b ] = [rz| λ a b . if a then b else false ] := rfl
example : [rz| λ a b c . a && b && c ] = [rz| λ a b c . if a then (if b then c else false) else false ] := rfl

-- `s >>= f` binds a `Maybe`, with a fresh variable for the payload
example : [rz| s f ⊢ s >>= f ] = [rz| s f ⊢ case s of in1 y . f y | in2 _ . nothing ] := rfl
example : [rz| f g x ⊢ g x >>= f ]
        = Term.case (app (var 1) (var 2)) (app (var 1) (var 0)) (in2 unit) := rfl

-- `▹` and `@` keep their parentheses in each other's arguments
example : [rz| f d ⊢ f ▹ d ] = [rz| f d ⊢ fmapE ⬝ f ⬝ d ] := rfl
example : [rz| x d ⊢ x @ d ] = [rz| x d ⊢ atOp ⬝ x ⬝ d ] := rfl
example : [rz| f x d ⊢ f ▹ (x @ d) ] = [rz| f x d ⊢ fmapE ⬝ f ⬝ (atOp ⬝ x ⬝ d) ] := rfl
example : [rz| f x d ⊢ x @ (f ▹ d) ] = [rz| f x d ⊢ atOp ⬝ x ⬝ (fmapE ⬝ f ⬝ d) ] := rfl

-- tuples are right-nested `pair`s
example : [rz| (unit, never) ] = pair unit never := rfl
example : [rz| λ a b c . (a, b, c) ] = lam (lam (lam (pair (var 2) (pair (var 1) (var 0))))) := rfl

-- `{e}` meta-applies; plain spine arguments stay object
example : [rz| smap {B} f s ] = [rz| smap B ⬝ f ⬝ s ] := rfl

-- … and so does a free head that is a `Term` itself, by the coercion `CoeFun Term`
example (c : _root_.Term) : [rz| x y ⊢ c x y ] = [rz| x y ⊢ c ⬝ x ⬝ y ] := rfl
-- not only `rfl`: the coercion is unfolded, the `Term` is the same expression
#guard_expr [rz| x y ⊢ unit x y ] =ₛ app (app unit (var 0)) (var 1)

-- a named context: the first name is the variable `0`
example : [rz| f g xs ⊢ f (g xs) ] = app (var 0) (app (var 1) (var 2)) := rfl
example : [rz| f ⊢ λ x . f x ] = lam (app (var 1) (var 0)) := rfl
example : [rz| ⊢ λ x . x ] = [rz| λ x . x ] := rfl

-- composition binds a fresh variable, which no name of the user's captures
example : [rz| f g ⊢ f ∘ g ] = lam (app (var 1) (app (var 2) (var 0))) := rfl
example : [rz| f g y ⊢ (f ∘ g) y ] = app (lam (app (var 1) (app (var 2) (var 0)))) (var 2) := rfl
example : [rz| f g h ⊢ f ∘ g ∘ h ] = [rz| f g h ⊢ λ x . f ((λ y . g (h y)) x) ] := rfl

-- a signal cons without its element type leaves a hole, for a calculation to solve
example (A : Typ) : sig A (var 0) (var 1) = sig A (var 0) (var 1) :=
  (rfl : [rz| x d ⊢ x :: d ] = sig A (var 0) (var 1))

-- juxtaposition continues on a line further right, under a saved position
example : [rz| f g xs ⊢ f
                          (g xs) ] = app (var 0) (app (var 1) (var 2)) := rfl

end

----------------------------------------------------------------------
-- Regression checks for the value notation.
----------------------------------------------------------------------

section
open Term Typ

-- the `.val` of `[rzv| e]` is `[rz| e]`
example : ([rzv| (unit, never) ]).val = [rz| (unit, never) ] := rfl
example : ([rzv| λ x . x x ]).val = lam (app (var 0) (var 0)) := rfl
example : ([rzv| in1 (wait (chan 0)) ]).val = in1 (wait (chan 0)) := rfl
example : ([rzv| cons {𝟭} unit ]).val = cons 𝟭 unit := rfl
example : ([rzv| delay (λ x . x x) ⧁ wait (chan 0) ]).val
        = appE (delay (lam (app (var 0) (var 0)))) (wait (chan 0)) := rfl

-- a value may reference another value in a term position (coerced via `.val`)
example (v : MVal) : ([rzv| (v, unit) ]).val = pair v.val unit := rfl
example (v : MVal) : ([rzv| delay unit ⧁ v ]).val = appE (delay unit) v.val := rfl

end
