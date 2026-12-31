import HoTT.HomotopyTypeTheory.TypeEquivalences


namespace UnitPath

def intro {x y: Unit} : Unit -> (x = y)
  := fun _ => .refl

def elim {x y: Unit} : x = y -> Unit
  := fun _ => ()


def equiv {x y: Unit} : (x=y) ≃ Unit
  := {
    func := elim
    proof_of_equiv := {
      right_inv := intro
      proof_of_right_inv := fun _ => .refl
      left_inv := intro
      proof_of_left_inv := fun p => p.induction (fun _ => .refl)
    }
  }



end UnitPath
