import HoTT.HomotopyTypeTheory.HomotopyEquivalences


def happly {A: Type u0} {B: A -> Type u1} {f g: (a:A) -> B a} :
  (f = g) -> f ~ g
:= let C := λ f g _ => f ~ g
   let c := λ _ _ => Path.refl
   ind_path C c f g


axiom function_extentionality {A: Type u0} {B: A -> Type u1} {f g: (a:A) -> B a} :
  IsEquiv (@happly A B f g)


noncomputable example {A: Type u0} {B: A -> Type u1} {f g: (a:A) -> B a} :
  (f = g) ≃ (f ~ g)
:= {
  func := happly
  proof_of_equiv := function_extentionality
}

noncomputable def fun_path_intro {A: Type u0} {B: A -> Type u1} {f g: (a:A) -> B a} :
  (f ~ g) -> (f = g)
:= function_extentionality.into_QInv.inv
