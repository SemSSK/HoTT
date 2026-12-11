import HoTT.HomotopyTypeTheory.HomotopyEquivalences

example {x y: Unit} : (x = y) ≃ Unit
:= {
  func := λ _ => ()
  proof_of_equiv :=
    {
      right_inv := λ _ => Path.refl
      proof_of_right_inv := λ _ => Path.refl
      left_inv := λ _ => Path.refl
      proof_of_left_inv := λ p =>
        let C := λ _ _ p => ((fun _ => Path.refl) ∘ fun _ => ()) p = id p
        let c := λ _ => Path.refl
        ind_path C c x y p
    }
}
