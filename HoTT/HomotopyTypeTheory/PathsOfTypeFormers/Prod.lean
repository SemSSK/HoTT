import HoTT.HomotopyTypeTheory.TypeEquivalences


def path_prod_elim {A B: Type u} {x y: A × B} (p: x = y) :
  (x.1 = y.1) × (x.2 = y.2)
:= (
  Prod.fst ⋆ p,
  Prod.snd ⋆ p
)

def path_prod_intro {A B: Type u} {a0 a1: A} {b0 b1: B} (p: a0 = a1) (q: b0 = b1):
  (a0,b0) = (a1, b1)
:= let C := λ a0 a1 p =>
    (b0 b1: B) ->
    (q: b0 = b1) ->
    (a0,b0) = (a1, b1)
   let c := sorry
   ind_path C c a0 a1 p b0 b1 q
