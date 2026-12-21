import HoTT.HomotopyTypeTheory.TypeEquivalences


def path_prod_elim {A B: Type u} {x y: A × B} (p: x = y) :
  (x.1 = y.1) × (x.2 = y.2)
:= (
  Prod.fst ⋆ p,
  Prod.snd ⋆ p
)

def path_prod_intro {A B: Type u} {a0 a1: A} {b0 b1: B}:
  (a0 = a1) × (b0 = b1)
 -> (a0,b0) = (a1, b1)
| (p,q) =>
   let C := λ a0 a1 _ =>
    {b0 b1: B} ->
    (q: b0 = b1) ->
    (a0,b0) = (a1, b1)
   let c := λ x _ _ q =>
    let D := λ b0 b1 _ => (x,b0) = (x, b1)
    let d := λ _ => Path.refl
    ind_path D d q
   ind_path C c p q


private def intro_elim_path_id {A B: Type u}
  {x y: A×B}
  (p: x = y) :
  (path_prod_intro ∘ path_prod_elim) p = id p
:= let C := λ _ _ p => (path_prod_intro ∘ path_prod_elim) p = id p
   let c := λ _ => Path.refl
   ind_path C c p

private def elim_intro_path_id
  {A B: Type u}
  {a0 a1: A}
  {b0 b1: B}:
  (pq:(a0 = a1) × (b0 = b1)) ->
  (path_prod_elim ∘ path_prod_intro) pq = id pq
| (p, q) =>

  let C := λ a0 a1 (p: a0=a1) =>
    {b0 b1: B} ->
    (q: b0 = b1) ->
    (path_prod_elim ∘ path_prod_intro) (p,q) = id (p,q)

  let c := λ _ _ _ q =>
      let D := λ (b0 b1) (q : b0 = b1) =>
        (path_prod_elim ∘ path_prod_intro) (.refl,q) = id (.refl,q)
      let d := λ _ =>
        Path.refl
      ind_path D d q

  ind_path C c p q

def path_prod_equiv {A B: Type u} {a0 a1: A} {b0 b1: B} :
  IsEquiv (@path_prod_intro A B a0 a1 b0 b1)
:= {
  right_inv := path_prod_elim
  proof_of_right_inv := intro_elim_path_id
  left_inv := path_prod_elim
  proof_of_left_inv := elim_intro_path_id
}
