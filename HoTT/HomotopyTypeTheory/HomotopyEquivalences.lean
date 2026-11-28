import HoTT.TypeTheory.DependentPair
import HoTT.HomotopyTypeTheory.PathFibrations


-- Homotopies are equivalences
def hom {P: A -> Type u} (f g: (x:A)-> P x)
:= ∀x, f x = g x

infix:50 " ~ " => hom

namespace hom

  def refl {P: A -> Type u} {f: (x:A)-> P x} : f ~ f
  := λ _ => Path.refl

  def symm {P: A -> Type u} {f g: (x:A)-> P x} :
  f ~ g -> g ~ f
  := λ homfg x => (homfg x).symm

  def trans {P: A -> Type u} {f g h: (x:A)-> P x} :
  f ~ g -> g ~ h -> f ~ h
  := λ homfg homgh x =>
    homfg x ▪ (homgh x)

  -- helpers
  def composition_assoc {A B C D: Type u} {f:A -> B} {g: B -> C} {h: C -> D} :
    h ∘ g ∘ f ~ (h ∘ g) ∘ f
  := λ _ => Path.refl

  def composition_left_id {f:A -> B} :
  f ~ id ∘ f
  := λ _ => Path.refl

  def composition_right_id {f:A -> B} :
  f ~ f ∘ id
  := λ _ => Path.refl
end hom



def hom_naturality {f g: A -> B} (x y: A) (H: f ~ g) (p: x = y) :
  (H x) ▪ (g ⋆ p) = (f ⋆ p) ▪ (H y)
:= let C := λ x y p => (H x) ▪ (g ⋆ p) = (f ⋆ p) ▪ (H y)
   let c := λ _ => trans_refl_right
   ind_path C c x y p



def hom_ap_commutative {f: A -> A} {x: A} (H: f ~ id) :
  H (f x) = f ⋆ H x
:= let naturality := hom_naturality (f x) x H (H x);
 let step0 := (λ y => H (f x) ▪ y) ⋆ (ap_id_idempotent (H x))
 |>.symm.trans naturality;
 let step1 := (λ p => p ▪ (H x).symm) ⋆ step0
 |>.symm.symm;
 let step2 := (path_trans_assoc).symm
 ▪ step1
 ▪ path_trans_assoc;

  (path_trans_p_psymm).symm
  ▪ step2
  ▪ path_trans_p_psymm


structure QInv (f: A -> B) where
  inv: B -> A
  proof_of_right_inv: f ∘ inv ~ id
  proof_of_left_inv: inv ∘ f ~ id


example : QInv (id (α := A))
:= {
  inv := id
  proof_of_right_inv := λ _ => Path.refl
  proof_of_left_inv := λ _ => Path.refl
}


def QInv.symm {f:A -> B} {qinv: QInv f} : QInv qinv.inv
:= {
  inv := f
  proof_of_right_inv := qinv.proof_of_left_inv
  proof_of_left_inv := qinv.proof_of_right_inv
}



example (x y z: A) (p: x = y) : QInv (p ▪ . : (y = z) -> (x = z))
:= QInv.mk (p.symm ▪ .)
  ( λ x =>
    let t : p ▪ p.symm = Path.refl := path_transitivity_left_inverse
    let t0 : p ▪ p.symm ▪ x = x :=
      path_trans_assoc.symm ▪
      (λ p => p ▪ x) ⋆ t;
    t0
  )
  (
    λ x =>
    let t : p.symm ▪ p = Path.refl := path_transitivity_right_inverse
    let t0 : p.symm ▪ p ▪ x = x :=
      path_trans_assoc.symm ▪
      (λ p => p ▪ x) ⋆ t;
    t0
  )


example (x y z: A) (p: x = y) : QInv (. ▪ p : (z = x) -> (z = y))
:= QInv.mk (. ▪ p.symm)
  (
    λ x =>
    let t : p.symm ▪ p = Path.refl := path_transitivity_right_inverse
    let t0 : x ▪ p.symm ▪ p = x :=
    (λ p => x ▪ p) ⋆ t
    |>.trans path_transitivity_right_identity.symm;
    path_trans_assoc ▪ t0
  )
  (
     λ x =>
    let t : p ▪ p.symm = Path.refl := path_transitivity_left_inverse
    let t0 : x ▪ p ▪ p.symm  = x :=
    (λ p => x ▪ p) ⋆ t
    |>.trans path_transitivity_right_identity.symm;
    path_trans_assoc ▪ t0
  )



-- transport P p.symm : P y -> P x
example (x y: A) (p: x = y) (P: A -> Type) : QInv (transport (P:=P) p)
:= QInv.mk (transport (P:=P) p.symm)
  (λ u =>
    let t0: transport (p.symm ▪ p) u = u :=
      (λ p => transport p u) ⋆ path_transitivity_right_inverse
    transport_dist_on_path_trans ▪ t0
  )
  (λ u =>
    let t0: transport (p ▪ p.symm) u = u :=
      (λ p => transport p u) ⋆ path_transitivity_left_inverse
    transport_dist_on_path_trans ▪ t0
  )


structure IsEquiv (f: A -> B) where
  right_inv: B -> A
  proof_of_right_inv: f ∘ right_inv ~ id
  left_inv: B -> A
  proof_of_left_inv: left_inv ∘ f ~ id

def QInv.into_IsEquiv {f: A -> B} (qinv: QInv f): IsEquiv f
:= {
  right_inv := qinv.inv
  proof_of_right_inv := qinv.proof_of_right_inv
  left_inv := qinv.inv
  proof_of_left_inv := qinv.proof_of_left_inv
}


def IsEquiv.into_QInv {f: A -> B} (isequiv: IsEquiv f): QInv f
:= {
  inv := isequiv.right_inv
  proof_of_right_inv := isequiv.proof_of_right_inv
  proof_of_left_inv := (
    let step0 : (isequiv.left_inv ∘ (f ∘ isequiv.right_inv) ∘ f) ~ id
    := λ x => (
      let step0 : isequiv.left_inv ∘ (f ∘ isequiv.right_inv) ∘ f ~ isequiv.left_inv ∘ (id) ∘ f
      := λ x =>  isequiv.left_inv ⋆ (isequiv.proof_of_right_inv (f x))
      let step1 : isequiv.left_inv ∘ (id) ∘ f ~ id
      := λ x => isequiv.proof_of_left_inv x
      step0.trans step1 x
    )
    let step1 : (isequiv.left_inv ∘ (f ∘ isequiv.right_inv) ∘ f) ~ isequiv.right_inv ∘ f
    := λ x => (
      let step1 : (isequiv.left_inv ∘ f) ∘ isequiv.right_inv ~ isequiv.right_inv
      := λ x => isequiv.proof_of_left_inv (isequiv.right_inv x);
      (step1) (f x)
    )
    step1.symm.trans step0
  )
}


structure TEquiv (A B: Type u) where
  func: A -> B
  proof_of_equiv: IsEquiv func


infix:50 " ≃ " => TEquiv



def TEquiv.refl {A: Type u} : A ≃ A
:= {
  func := id
  proof_of_equiv := {
    right_inv := id
    proof_of_right_inv := (Path.refl_ .)
    left_inv := id
    proof_of_left_inv := (Path.refl_ .)
  }
}

def TEquiv.symm {A B: Type u} {f: A ≃ B} : B ≃ A
:=
  let qinv :=  f.proof_of_equiv.into_QInv
  {
    func := qinv.inv
    proof_of_equiv := qinv.symm.into_IsEquiv
  }



def TEquiv.trans {A B C: Type u} {f: A ≃ B} {g: B ≃ C} : A ≃ C
:=
  let fqinv := f.proof_of_equiv.into_QInv
  let gqinv := g.proof_of_equiv.into_QInv
  let func :=  g.func ∘ f.func
  let proof_of_qinv : QInv func
  := {
    inv := fqinv.inv ∘ gqinv.inv
    proof_of_right_inv := (
      let step : g.func ∘ (f.func ∘ fqinv.inv) ∘ gqinv.inv ~ g.func ∘ gqinv.inv
      := λ x => g.func ⋆ fqinv.proof_of_right_inv (gqinv.inv x)
      step.trans gqinv.proof_of_right_inv
    )
    proof_of_left_inv := (
      let step : fqinv.inv ∘ (gqinv.inv ∘ g.func) ∘ f.func  ~  fqinv.inv ∘ f.func
      := λ x => fqinv.inv ⋆ gqinv.proof_of_left_inv (f.func x)
      step.trans fqinv.proof_of_left_inv
    )
  }
  {
    func := func
    proof_of_equiv := proof_of_qinv.into_IsEquiv
  }
