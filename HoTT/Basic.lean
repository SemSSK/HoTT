import HoTT.TypeTheory.Path

-- example {x y: A} (p q: Eq x y): Eq p q
-- := rfl

-- def K {A : Type} {x : A} (p : Path x x) : Path p Path.refl :=
--   match p with
--   | .refl => Path.refl
