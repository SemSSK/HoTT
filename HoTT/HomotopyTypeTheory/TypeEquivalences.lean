import HoTT.HomotopyTypeTheory.HomotopyEquivalences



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


def Sum.left_neutral_equiv : (Empty ⊕ S) ≃ S
:= let f
      | .inr s => s
   let f_inv: QInv f
    := {
      inv := .inr
      proof_of_right_inv _ := Path.refl
      proof_of_left_inv
        | .inr _ => Path.refl
    }
{
  func := f
  proof_of_equiv := f_inv.into_IsEquiv
}


def Sum.right_neutral_equiv : (S ⊕ Empty) ≃ S
:= let f
      | .inl s => s
   let f_inv: QInv f := {
     inv := .inl
     proof_of_right_inv _ := Path.refl
     proof_of_left_inv
      | .inl _ => Path.refl
   }
   {
    func := f
    proof_of_equiv := f_inv.into_IsEquiv
   }

def Sum.comm_equiv : (A ⊕ B) ≃ (B ⊕ A)
:= let f
      | .inl s => .inr s
      | .inr s => .inl s
   let f_inv : QInv f := {
     inv
      | .inl s => .inr s
      | .inr s => .inl s
     proof_of_right_inv
      | .inl _ => Path.refl
      | .inr _ => Path.refl
     proof_of_left_inv
      | .inl _ => Path.refl
      | .inr _ => Path.refl
   }

   {
    func := f
    proof_of_equiv := f_inv.into_IsEquiv
   }


def Sum.assoc_equiv: ((A ⊕ B) ⊕ C) ≃ (A ⊕ (B ⊕ C))
:= let f
     | .inr c =>  .inr (.inr c)
     | .inl (.inr b) => .inr (.inl b)
     | .inl (.inl a) => .inl a

   let f_inv : QInv f := {
     inv
      | .inl a => .inl (.inl a)
      | .inr (.inl b) => .inl (.inr b)
      | .inr (.inr c) => .inr c
     proof_of_right_inv
      | .inl _ => Path.refl
      | .inr (.inl _) => Path.refl
      | .inr (.inr _) => Path.refl
     proof_of_left_inv
      | .inr _ => Path.refl
      | .inl (.inr _) => Path.refl
      | .inl (.inl _) => Path.refl
   }

   {
     func := f
     proof_of_equiv := f_inv.into_IsEquiv
   }



def Prod.left_empty_equiv : (Empty × S) ≃ Empty
:= let f | (e,_) => e
   let f_inv : QInv f := {
     inv := Empty.elim
     proof_of_right_inv e := e.elim
     proof_of_left_inv | (e,_) => e.elim
   }
   {
     func := f
     proof_of_equiv := f_inv.into_IsEquiv
   }


def Prod.right_empty_equiv : (S × Empty) ≃ Empty
:= let f | (_,e) => e
   let f_inv : QInv f := {
     inv := Empty.elim
     proof_of_right_inv e := e.elim
     proof_of_left_inv | (_,e) => e.elim
   }
   {
     func := f
     proof_of_equiv := f_inv.into_IsEquiv
   }


def Prod.left_neutral_equiv : (Unit × S) ≃ S
:= let f | (_, s) => s
   let f_inv : QInv f := {
     inv := ((), .)
     proof_of_right_inv _ := Path.refl
     proof_of_left_inv _ := Path.refl
   }

   {
     func := f
     proof_of_equiv := f_inv.into_IsEquiv
   }

def Prod.right_neutral_equiv : (S × Unit) ≃ S
:= let f | (s, _) => s
   let f_inv : QInv f := {
     inv := (., ())
     proof_of_right_inv _ := Path.refl
     proof_of_left_inv _ := Path.refl
   }

   {
     func := f
     proof_of_equiv := f_inv.into_IsEquiv
   }


def Prod.comm_equiv : (A × B) ≃ (B × A)
:= let f | (a, b) => (b, a)
   let f_inv : QInv f := {
     inv | (b, a) => (a, b)
     proof_of_right_inv _ := Path.refl
     proof_of_left_inv _ := Path.refl
   }

   {
     func := f
     proof_of_equiv := f_inv.into_IsEquiv
   }


def Prod.assoc_equiv : ((A × B) × C) ≃ (A × B × C)
:= let f | ((a, b), c) => (a, b, c)
   let f_inv : QInv f := {
     inv | (a, b, c) => ((a, b), c)
     proof_of_right_inv _ := Path.refl
     proof_of_left_inv _ := Path.refl
   }

   {
     func := f
     proof_of_equiv := f_inv.into_IsEquiv
   }


def prod_sum_dist_equiv : (A × (B ⊕ C)) ≃ ((A×B) ⊕ (A×C))
:= let f
    | (a, .inl b) => .inl (a,b)
    | (a, .inr c) => .inr (a,c)
   let f_inv : QInv f := {
      inv
        | .inl (a,b) => (a, .inl b)
        | .inr (a,c) => (a, .inr c)
      proof_of_right_inv
        | .inl (_,_) => Path.refl
        | .inr (_,_) => Path.refl
      proof_of_left_inv
        | (_, .inl _) => Path.refl
        | (_, .inr _) => Path.refl
    }
   {
    func := f
    proof_of_equiv := f_inv.into_IsEquiv
   }


def sum_prod_dist : ((B ⊕ C) × A) ≃ ((B×A) ⊕ (C×A))
:= let f
    | (.inl b,a) => .inl (b,a)
    | (.inr c,a) => .inr (c,a)
   let f_inv : QInv f := {
      inv
        | .inl (b,a) => (.inl b,a)
        | .inr (c,a) => (.inr c,a)
      proof_of_right_inv
        | .inl (_,_) => Path.refl
        | .inr (_,_) => Path.refl
      proof_of_left_inv
        | (.inl _, _) => Path.refl
        | (.inr _, _) => Path.refl
    }
   {
    func := f
    proof_of_equiv := f_inv.into_IsEquiv
   }
