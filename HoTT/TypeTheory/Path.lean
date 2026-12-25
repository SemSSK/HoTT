import Lean.Elab

private inductive prePath {A: Type u} : A -> A -> Type u
| refl {a: A} : prePath a a

def Path {A: Type u} : A -> A -> Type u := prePath

def Path.refl {a: A} : Path a a := prePath.refl

def Path.refl_ (a: A) : Path a a := prePath.refl


@[elab_as_elim]
def ind_path {A : Type u}
            (C: ∀x y, (p : Path x y) -> Type v)
            (c:∀x, C x x prePath.refl)
            {x y : A}
            (p : Path x y) :
            C x y p
:= @prePath.casesOn  A x (fun b (q : prePath x b) => C x b q) y p (c x)


@[elab_as_elim]
def Path.induction {A : Type u}
            {C: ∀x y, (p : Path x y) -> Type v}
            {x y : A}
            (p : Path x y)
            (c:∀x, C x x prePath.refl):
            C x y p
:= ind_path C c p

infix:50 (priority := high) " = " => Path
