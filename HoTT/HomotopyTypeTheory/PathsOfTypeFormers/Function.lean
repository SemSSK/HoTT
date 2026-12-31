import HoTT.HomotopyTypeTheory.TypeEquivalences

namespace FunctionPath
  def elim {A: Type u₀} {B: A -> Type u₁} {f g: forall a, B a} (p: f = g) : f ~ g
  := p.induction fun _ _ => .refl

  axiom equiv {A: Type u₀} {B: A -> Type u₁} {f g: forall a, B a} :
    QInv (@elim A B f g)

  noncomputable def intro {A: Type u₀} {B: A -> Type u₁} {f g: forall a, B a}
    (h: f ~ g) : f = g
  := equiv.inv h

  noncomputable def tequiv {A: Type u₀} {B: A -> Type u₁} {f g: forall a, B a} :
    (f = g) ≃ (f ~ g)
  := {
    func := elim
    proof_of_equiv := equiv.into_IsEquiv
  }

  noncomputable def refl {A: Type u₀}
    {B: A -> Type u₁}
    {f: forall a, B a} :
    Path.refl_ f = intro fun _ => .refl
  := equiv.into_IsEquiv.proof_of_left_inv.symm .refl


  noncomputable def symm {A: Type u₀}
    {B: A -> Type u₁}
    {f g: forall a, B a}
    (α : f = g):
    α.symm = intro (fun a => (elim α a).symm)
  := α.induction fun _ =>
      (equiv.into_IsEquiv.proof_of_left_inv.symm .refl)

  noncomputable def trans {A: Type u₀}
    {B: A -> Type u₁}
    {f g h: forall a, B a}
    (α: f = g) (β: g = h):
    α ▪ β = intro (fun a => (elim α).trans (elim β) a)
  := α.induction (fun _ β =>
      β.induction fun _ =>
        equiv.into_IsEquiv.proof_of_left_inv.symm .refl
    ) β

  noncomputable def map_into_naturality {A: X -> Type u₀} {B: X -> Type u₁}
    {x₁ x₂: X}
    (p: x₁ = x₂)
    (f: A x₁ -> B x₁) :
    let A_to_B x := A x -> B x
    transport (P:= A_to_B) p f = fun x => transport p (transport p.symm x |> f)
  := p.induction (fun _ _ => .refl) f




end FunctionPath
