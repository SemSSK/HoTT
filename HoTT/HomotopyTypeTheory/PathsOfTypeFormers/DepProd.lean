import HoTT.HomotopyTypeTheory.TypeEquivalences
open Lean



namespace SigmaPath

  def elim {P: A -> Type u0} {x y: (a:A) × P a} (p: x = y) :
    (q: x.fst = y.fst) × (transport q x.snd = y.snd)
  := p.induction (λ _ =>
      ⟨Path.refl, Path.refl⟩
    )

  def intro {P: A -> Type u0} {a b: A} {u: P a} {v: P b} :
    (p: a = b) × (transport p u = v) -> Sigma.mk a u = ⟨b,v⟩
  | ⟨p, q⟩ =>
    p.induction (λ x _ _ q =>
      (Sigma.mk x) ⋆ q
    ) u v q

  def intro₂ {P: A -> Type u0} {a b: A} {u: P a} {v: P b} :
   (p: a = b) -> (transport p u = v) -> Sigma.mk a u = ⟨b,v⟩
  | p, q => intro ⟨p, q⟩

  private def intro_elim_path_id {P: A -> Type u0}
    {x y: (a:A) × P a}
    (p: x = y):
    (intro ∘ elim) p = p
  := p.induction (λ _ => Path.refl)

  private def elim_intro_path_id {P: A -> Type u0} {a b: A} {u: P a} {v: P b}
    (pq: (p: a = b) × (transport p u = v)) :
    (elim ∘ intro) pq = pq
  := let ⟨p, q⟩ := pq;
   p.induction (λ x _u _v q =>
    let C := λ (u v: P x) (q: u = v) => (elim ∘ intro) ⟨Path.refl, q⟩ = ⟨Path.refl, q⟩
    let c := λ _u => .refl
    ind_path C c q
   ) u v q


  def equiv {P: A -> Type u0} {a b: A} {u: P a} {v: P b}:
    (Sigma.mk a u = ⟨b, v⟩) ≃ ((p: a=b) × transport p u = v)
  := let f := elim
     let f_inv : QInv f := {
       inv := intro
       proof_of_right_inv := λ x => elim_intro_path_id x
       proof_of_left_inv := λ x => intro_elim_path_id x
     }
     {
       func := f
       proof_of_equiv := f_inv.into_IsEquiv
     }

  def refl {P: A -> Type u0} {x: (a:A) × P a} :
    (Path.refl_ x) = intro ⟨.refl_ x.fst, .refl_ x.snd⟩
  := Path.refl

  def symm {P: A -> Type u0} {x y: (a:A) × P a} (p: x = y):
    let q : transport (Sigma.fst ⋆ p).symm y.snd = x.snd
    := p.induction (fun _ => Path.refl)
    p.symm = intro ⟨(Sigma.fst ⋆ p).symm, q⟩
  := p.induction fun _ => .refl




  def trans {P: A -> Type u0} {x y z: (a:A) × P a} (p: x = y) (q: y = z):

    let r : transport ((Sigma.fst ⋆ p) ▪ Sigma.fst ⋆ q) x.snd = z.snd
      := p.induction (fun _ q =>
        q.induction fun _ => .refl
      ) q

    (p ▪ q) =
      intro ⟨ (Sigma.fst ⋆ p) ▪ (Sigma.fst ⋆ q), r⟩

  := p.induction (fun _ q =>
        q.induction fun _ => .refl
      ) q



  def map_into_naturality
    {P: A -> Type u}
    {Q: (x: A) × P x -> Type v}
    {x y: A}
    (p: x = y)
    (u:  (v: P x) × Q ⟨x,v⟩ ) :
    let f x :=  (v: P x) × Q ⟨x,v⟩
    let ⟨u₁, u₂⟩ := u
    let r :  Q ⟨y, (transport p u₁)⟩
     := transport (intro₂ p .refl) u₂
    transport (P := f) p u = ⟨transport p u₁, r⟩
  := p.induction (fun _ _ => .refl) u


  -- {g: A -> A'} {h: B -> B'} {x y: A × B}
  --   (p: x.fst = y.fst) (q: x.snd = y.snd) :
  --   let f := λ (a,b) => (g a, h b)
  --   f ⋆ intro (p,q) = intro (g ⋆ p, h ⋆ q)

  example
    {P: A -> Type u₀}
    {Q: A' -> Type u₁}
    {g: A -> A'} {h: (x:A) -> P x -> Q (g x)}
    {a₁ a₂: A} {u₁: P a₁} {u₂: P a₂}
    (p: a₁ = a₂) (q: transport p u₁ = u₂) :

    let f : (x:A) × (P x) -> (x':A') × Q x'
      := fun ⟨x, u⟩ => ⟨g x, h x u⟩

    let r : transport (g ⋆ p) (h a₁ u₁) = h a₂ u₂
      := p.induction (fun x _ _ q =>
        (h x) ⋆ q
      ) u₁ u₂ q

    f ⋆ intro₂ p q = intro₂ (g ⋆ p) r

  := sorry


end SigmaPath
