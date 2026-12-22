private inductive prePath {A: Type u} : A -> A -> Type u
| refl {a: A} : prePath a a

def Path {A: Type u} : A -> A -> Type u := prePath

def Path.refl {a: A} : Path a a := prePath.refl

macro:max x:term ".refl" : term => `(Path.refl (a:=$x))


def ind_path {A : Type u}
            (C: ∀x y, (p : Path x y) -> Type v)
            (c:∀x, C x x prePath.refl)
            {x y : A}
            (p : Path x y) :
            C x y p
:= @prePath.casesOn  A x (fun b (q : prePath x b) => C x b q) y p (c x)


infix:50 (priority := high) " = " => Path
