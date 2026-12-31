import HoTT.HomotopyTypeTheory.TypeEquivalences


namespace ProdPath

  def elim {x y: A × B} (p: x = y) :
    (x.1 = y.1) × (x.2 = y.2)
  := (
    Prod.fst ⋆ p,
    Prod.snd ⋆ p
  )

  def intro {a0 a1: A} {b0 b1: B}:
    (a0 = a1) × (b0 = b1)
  -> (a0,b0) = (a1, b1)
  | (p,q) => p.induction (λ _ =>
      q.induction λ _ => .refl
    )


  private def intro_elim_path_id
    {x y: A×B}
    (p: x = y) :
    (intro ∘ elim) p = id p
  := p.induction λ _ => .refl

  private def elim_intro_path_id
    {a0 a1: A}
    {b0 b1: B}:
    (pq:(a0 = a1) × (b0 = b1)) ->
    (elim ∘ intro) pq = id pq
  | (p, q) =>
    p.induction λ _ =>
      q.induction λ _ => .refl

  def equiv {a0 a1: A} {b0 b1: B} :
    IsEquiv (@intro A B a0 a1 b0 b1)
  := {
    right_inv := elim
    proof_of_right_inv := intro_elim_path_id
    left_inv := elim
    proof_of_left_inv := elim_intro_path_id
  }

  example {a0 a1: A} {b0 b1: B} :
    ((a0=a1) × (b0=b1)) ≃ ((a0, b0) = (a1, b1))
  := {
    func := intro
    proof_of_equiv := equiv
  }

  def refl {x: A × B} :
    (Path.refl_ x) = intro (Path.refl (a:=x.fst), Path.refl (a:=x.snd))
  := Path.refl

  def symm {x y: A × B} (p: x = y):
    p.symm = intro ((Prod.fst ⋆ p).symm, (Prod.snd ⋆ p).symm)
  := p.induction λ _ => .refl


  def trans {x y z: A × B} (p: x = y) (q: y = z) :
    (p ▪ q) =
    intro ((Prod.fst ⋆ p) ▪ (Prod.fst ⋆ q),(Prod.snd ⋆ p) ▪ (Prod.snd ⋆ q))
  := p.induction
    (λ _ q => q.induction λ _ => .refl ) q


  def trans.v2 {x y z: A × B} (p: x = y) (q: y = z) :
    let lhs := intro ((Prod.fst ⋆ p) ▪ (Prod.fst ⋆ q),(Prod.snd ⋆ p) ▪ (Prod.snd ⋆ q))
    (p ▪ q) = lhs
  := let lhs := intro ((Prod.fst ⋆ p) ▪ (Prod.fst ⋆ q),(Prod.snd ⋆ p) ▪ (Prod.snd ⋆ q))

    let step0 : (p ▪ q) = intro ((Prod.fst ⋆ p▪q),(Prod.snd ⋆ p ▪ q))
      := equiv.proof_of_right_inv.symm (p▪q)

    let step1 : intro ((Prod.fst ⋆ p▪q),(Prod.snd ⋆ p ▪ q)) = lhs
      := intro ⋆
      intro (ap_dist_on_path_trans Prod.fst p q, ap_dist_on_path_trans Prod.snd p q)

    step0 ▪ step1

  example  {x y z : A × B} (p : x = y) (q : y = z) :
    trans p q = trans.v2 p q
  := p.induction
      (λ _ q => q.induction λ _ => .refl)
      q


  def map_into_naturality
    {A B: Z -> Type u}
    {z w: Z}
    {p: z = w}
    {x: A z × B z}:
    let AxB := λ x => A x × B x
    transport (P:=AxB) p x = (transport p x.fst, transport p x.snd)
  := p.induction (λ _ _ => .refl) x


  def ap_functoriality {g: A -> A'} {h: B -> B'} {x y: A × B}
    (p: x.fst = y.fst) (q: x.snd = y.snd) :
    let f := λ (a,b) => (g a, h b)
    f ⋆ intro (p,q) = intro (g ⋆ p, h ⋆ q)
  := p.induction λ _ =>
      q.induction λ _ => .refl



  -- esotheric nonsense

  def apd_naturality
    {A': A -> Type u0} {B': B -> Type u1}
    {g: ∀ a, A' a} {h: ∀ b, B' b}
    {a0 a1: A}
    {b0 b1: B}
    {p: a0 = a1} {q: b0 = b1}:
    (transport p (g a0), transport q (h b0)) = (g a1, h b1)
  := intro (apd g p, apd h q)


  def transport_naturality
    {A': A -> Type u0} {B': B -> Type u1}
    {g: ∀ a, A' a} {h: ∀ b, B' b}
    {a1 a2: A} {b1 b2: B}
    (p: a1 = a2)
    (q: b1 = b2):
    let pq := intro (p,q)
    let P := λ (a, b) => A' a × B' b
    let f : ∀ x, P x := λ (a, b) => (g a, h b)
    transport pq (f (a1,b1)) = (transport p (g a1), transport q (h b1))
  := p.induction λ _ =>
      q.induction λ _ => .refl



  def path_prod_thingy
    {A': A -> Type u0} {B': B -> Type u1}
    {g: ∀ a, A' a} {h: ∀ b, B' b}
    {a1 a2: A} {b1 b2: B}
    (p: a1 = a2) (q: b1 = b2) :

    let pq := intro (p,q)

    let P := λ (a, b) => A' a × B' b

    let f : ∀ x: A × B,  P x := λ (a,b) => (g a, h b)

    let r :  (transport p (g a1), transport q (h b1)) = (g a2, h b2)
      := apd_naturality

    let s : transport (pq) (f (a1,b1)) = f (a2, b2)
      := apd f (pq)


    let t :
      transport (pq) (f (a1,b1)) = (transport p (g a1), transport q (h b1))
      := transport_naturality p q

    s = t ▪ r
  :=
    p.induction λ _ =>
      q.induction λ _ => .refl


end ProdPath
