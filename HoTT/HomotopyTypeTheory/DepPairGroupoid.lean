import HoTT.HomotopyTypeTheory.HomotopyEquivalences


private def f {P: A -> Type u} (w w': DepPair A P) (p: w = w') :
DepPair (w.fst = w'.fst) (λ p => transport p w.snd = w'.snd)
:= let C := λ w w' p  => (transport (DepPair.fst ⋆ p) w.snd) = w'.snd
   let c := λ _ => Path.refl
   ⟨DepPair.fst ⋆ p, ind_path C c w w' p⟩


private def f_inv {P: A -> Type u} (w w': DepPair A P) :
  (DepPair (w.fst = w'.fst) (λ p => transport p w.snd = w'.snd)) ->
  w = w'
:= match w, w' with
   | ⟨x, y⟩, ⟨x', y'⟩ =>
    λ ⟨p1,p2⟩ =>
    let C := λ (x:A) (x':A) (p1: x=x') =>
      (y: P x) ->
      (y': P x') ->
      (transport p1 y = y') ->
      DepPair.intro x y = ⟨x', y'⟩
    let c := λ x y y' p2 =>
      let D := λ y y' _ => DepPair.intro x y = ⟨x, y'⟩
      let d := λ _ => Path.refl
      ind_path D d y y' p2
    ind_path C c x x' p1 y y' p2


private def proof_of_right_inv {P: A -> Type u} (w w': DepPair A P) :
   f w w' ∘ f_inv w w' ~ id
:= λ ⟨p1, p2⟩ =>
  let C := λ x x' (p1: x = x') =>
    (y : P x) -> (y': P x') ->
    (p2 : transport p1 y = y') ->
    (f ⟨x,y⟩ ⟨x',y'⟩ ∘ f_inv ⟨x,y⟩ ⟨x',y'⟩) ⟨p1,p2⟩ = id ⟨p1,p2⟩
  let c : ∀ x, C x x Path.refl :=
    λ x y y' p2 =>
      let D := λ y y' p2 =>
        (f ⟨x,y⟩ ⟨x,y'⟩ ∘ f_inv ⟨x,y⟩ ⟨x,y'⟩) ⟨Path.refl,p2⟩ = id ⟨Path.refl,p2⟩
      let d := λ _ => Path.refl
      ind_path D d y y' p2
  ind_path C c w.fst w'.fst p1 w.snd w'.snd p2

private def proof_of_left_inv {P: A -> Type u} (w w': DepPair A P) :
   f_inv w w' ∘ f w w' ~ id
:= λ p =>
  let C := λ w w' p => (f_inv w w' ∘ f w w') p = id p
  let c := λ _ => Path.refl
  ind_path C c w w' p

def depPair_path_iff_elem_path {P: A -> Type u} (w w': DepPair A P) :
  (w = w') ≃ DepPair (w.fst = w'.fst) (λ p => transport p w.snd = w'.snd)
:= {
  func := f w w'
  proof_of_equiv := {
    right_inv := f_inv w w'
    proof_of_right_inv := proof_of_right_inv w w'
    left_inv := f_inv w w'
    proof_of_left_inv := proof_of_left_inv w w'
  }
}
