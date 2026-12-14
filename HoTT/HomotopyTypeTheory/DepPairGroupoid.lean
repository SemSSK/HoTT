import HoTT.HomotopyTypeTheory.HomotopyEquivalences


private def depPair_path_elim {P: A -> Type u} (w w': (a:A) × P a) (p: w = w') :
   (p: w.fst = w'.fst) × (transport p w.snd = w'.snd)
:= let C := λ w w' p  => (transport (Sigma.fst ⋆ p) w.snd) = w'.snd
   let c := λ _ => Path.refl
   ⟨Sigma.fst ⋆ p, ind_path C c w w' p⟩


private def depPair_path_intro {P: A -> Type u} {w w': (a:A) × P a} :
  let ⟨a,u⟩ := w
  let ⟨a',u'⟩ := w'
  (p:a = a') × transport p u = u' ->
  w = w'
:= match w, w' with
   | ⟨x, y⟩, ⟨x', y'⟩ =>
    λ ⟨p1,p2⟩ =>
    let C := λ (x:A) (x':A) (p1: x=x') =>
      (y: P x) ->
      (y': P x') ->
      (transport p1 y = y') ->
      Sigma.mk x y = ⟨x', y'⟩
    let c := λ x y y' p2 =>
      let D := λ y y' _ => Sigma.mk x y = ⟨x, y'⟩
      let d := λ _ => Path.refl
      ind_path D d y y' p2
    ind_path C c x x' p1 y y' p2


private def proof_of_right_inv {P: A -> Type u} (w w': (a:A) × P a) :
   depPair_path_elim w w' ∘ depPair_path_intro ~ id
:= λ ⟨p1, p2⟩ =>
  let C := λ x x' (p1: x = x') =>
    (y : P x) -> (y': P x') ->
    (p2 : transport p1 y = y') ->
    (depPair_path_elim ⟨x,y⟩ ⟨x',y'⟩ ∘ depPair_path_intro) ⟨p1,p2⟩ = id ⟨p1,p2⟩
  let c : ∀ x, C x x Path.refl :=
    λ x y y' p2 =>
      let D := λ y y' p2 =>
        (depPair_path_elim ⟨x,y⟩ ⟨x,y'⟩ ∘ depPair_path_intro) ⟨Path.refl,p2⟩ = id ⟨Path.refl,p2⟩
      let d := λ _ => Path.refl
      ind_path D d y y' p2
  ind_path C c w.fst w'.fst p1 w.snd w'.snd p2

private def proof_of_left_inv {P: A -> Type u} (w w': (a:A) × P a) :
   depPair_path_intro ∘ depPair_path_elim w w' ~ id
:= λ p =>
  let C := λ w w' p => (depPair_path_intro ∘ depPair_path_elim w w') p = id p
  let c := λ _ => Path.refl
  ind_path C c w w' p

def depPair_path_iff_elem_path {P: A -> Type u} (w w': (a:A) × P a) :
  (w = w') ≃ Σ(p:w.fst = w'.fst), transport p w.snd = w'.snd
:= {
  func := depPair_path_elim w w'
  proof_of_equiv := {
    right_inv := depPair_path_intro
    proof_of_right_inv := proof_of_right_inv w w'
    left_inv := depPair_path_intro
    proof_of_left_inv := proof_of_left_inv w w'
  }
}


def depPair_map_in_naturality {A: Type u}
  {P: A -> Type u_0}
  {Q: (a:A) × P a -> Type u_1}
  {x y: A}
  {p: x = y}
  {w: (u:P x) × Q ⟨x, u⟩}
  :
  let u := w.fst;
  let z := w.snd;
  let v := transport p u;
  let q := depPair_path_intro (w:=⟨x,u⟩) (w':=⟨y,v⟩) ⟨p, Path.refl⟩
  transport (P := λ x => (u:P x) × Q ⟨x, u⟩) p w
  = ⟨
      v,
      transport q z
    ⟩
:= let C := λ x y p =>
  let f := λ u => Q ⟨x, u⟩
  (w: (u:P x) × f u) ->
  let u := w.fst;
  let z := w.snd;
  let v := transport p u;
  let q := depPair_path_intro (w:=⟨x,u⟩) (w':=⟨y,v⟩) ⟨p, Path.refl⟩
  transport (P := λ x => (u:P x) × Q ⟨x, u⟩) p w
  = ⟨
      v,
      transport q z
    ⟩
  let c := λ _ _ => Path.refl
  ind_path C c x y p w


def ap_depPair {A: Type u0} {B: A -> Type u1}
  {C: Type u2} {D: C -> Type u3}
  {g: A -> C} {h: (a:A)-> B a -> D (g a)}
  {x y: (a:A) × B a}
  {p: x.fst = y.fst}
  {q: transport p x.snd = y.snd}:
  let f : (a:A) × B a -> (c: C) × D c := λ ⟨a,u⟩ => ⟨g a, h a u⟩
  let r :
    transport (g ⋆ p) (h x.fst x.snd) =
      h y.fst (transport p x.snd) := sorry
  let q' := r ▪ (h y.fst) ⋆ q
  f ⋆ (depPair_path_intro ⟨p,q⟩) = depPair_path_intro ⟨g ⋆ p, q'⟩
:= sorry
