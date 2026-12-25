import HoTT.HomotopyTypeTheory.TypeEquivalences

def path_prod_elim {x y: A × B} (p: x = y) :
  (x.1 = y.1) × (x.2 = y.2)
:= (
  Prod.fst ⋆ p,
  Prod.snd ⋆ p
)

def path_prod_intro {a0 a1: A} {b0 b1: B}:
  (a0 = a1) × (b0 = b1)
 -> (a0,b0) = (a1, b1)
| (p,q) => p.induction (λ _ =>
    q.induction λ _ => .refl
  )


private def intro_elim_path_id
  {x y: A×B}
  (p: x = y) :
  (path_prod_intro ∘ path_prod_elim) p = id p
:= p.induction λ _ => .refl

private def elim_intro_path_id
  {a0 a1: A}
  {b0 b1: B}:
  (pq:(a0 = a1) × (b0 = b1)) ->
  (path_prod_elim ∘ path_prod_intro) pq = id pq
| (p, q) =>
  p.induction λ _ =>
    q.induction λ _ => .refl

def path_prod_equiv {a0 a1: A} {b0 b1: B} :
  IsEquiv (@path_prod_intro A B a0 a1 b0 b1)
:= {
  right_inv := path_prod_elim
  proof_of_right_inv := intro_elim_path_id
  left_inv := path_prod_elim
  proof_of_left_inv := elim_intro_path_id
}


def path_prod_refl {x: A × B} :
  (Path.refl_ x) = path_prod_intro (Path.refl (a:=x.fst), Path.refl (a:=x.snd))
:= Path.refl

def path_prod_symm {x y: A × B} (p: x = y):
  p.symm = path_prod_intro ((Prod.fst ⋆ p).symm, (Prod.snd ⋆ p).symm)
:= p.induction λ _ => .refl


def path_prod_trans {x y z: A × B} (p: x = y) (q: y = z) :
  (p ▪ q) =
  path_prod_intro ((Prod.fst ⋆ p) ▪ (Prod.fst ⋆ q),(Prod.snd ⋆ p) ▪ (Prod.snd ⋆ q))
:= p.induction
   (λ _ q => q.induction λ _ => .refl ) q


def path_prod_trans.v2 {x y z: A × B} (p: x = y) (q: y = z) :
  let lhs := path_prod_intro ((Prod.fst ⋆ p) ▪ (Prod.fst ⋆ q),(Prod.snd ⋆ p) ▪ (Prod.snd ⋆ q))
  (p ▪ q) = lhs
:= let lhs := path_prod_intro ((Prod.fst ⋆ p) ▪ (Prod.fst ⋆ q),(Prod.snd ⋆ p) ▪ (Prod.snd ⋆ q))

  let step0 : (p ▪ q) = path_prod_intro ((Prod.fst ⋆ p▪q),(Prod.snd ⋆ p ▪ q))
    := path_prod_equiv.proof_of_right_inv.symm (p▪q)

  let step1 : path_prod_intro ((Prod.fst ⋆ p▪q),(Prod.snd ⋆ p ▪ q)) = lhs
    := path_prod_intro ⋆
    path_prod_intro (ap_dist_on_path_trans Prod.fst p q, ap_dist_on_path_trans Prod.snd p q)

  step0 ▪ step1

example  {x y z : A × B} (p : x = y) (q : y = z) :
  path_prod_trans p q = path_prod_trans.v2 p q
:= p.induction
    (λ _ q => q.induction λ _ => .refl)
    q


def Prod.map_into_naturality
  {A B: Z -> Type u}
  {z w: Z}
  {p: z = w}
  {x: A z × B z}:
  let AxB := λ x => A x × B x
  transport (P:=AxB) p x = (transport p x.fst, transport p x.snd)
:= p.induction (λ _ _ => .refl) x


example {g: A -> A'} {h: B -> B'} {x y: A × B}
  (p: x.fst = y.fst) (q: x.snd = y.snd) :
  let f := λ (a,b) => (g a, h b)
  f ⋆ path_prod_intro (p,q) = path_prod_intro (g ⋆ p, h ⋆ q)
:= p.induction λ _ =>
    q.induction λ _ => .refl



-- esotheric nonsense

def prod_map
  {A': A -> Type u0} {B': B -> Type u1}
  (g: ∀ a, A' a) (h: ∀ b, B' b)
  (x: A × B) :
  A' x.fst × B' x.snd
:= (g x.fst, h x.snd)


def apd_prod
  {A': A -> Type u0} {B': B -> Type u1}
  {g: ∀ a, A' a} {h: ∀ b, B' b}
  {a0 a1: A}
  {b0 b1: B}
  {p: a0 = a1} {q: b0 = b1}:
  (transport p (g a0), transport q (h b0)) = (g a1, h b1)
:= path_prod_intro (apd g p, apd h q)




def transport_path_prod
  {A': A -> Type u0} {B': B -> Type u1}
  {g: ∀ a, A' a} {h: ∀ b, B' b}
  {a1 a2: A} {b1 b2: B}
  (p: a1 = a2)
  (q: b1 = b2):
  let pq := path_prod_intro (p,q)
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

  let pq := path_prod_intro (p,q)

  let P := λ (a, b) => A' a × B' b

  let f : ∀ x: A × B,  P x := λ (a,b) => (g a, h b)

  let r :  (transport p (g a1), transport q (h b1)) = (g a2, h b2)
    := apd_prod

  let s : transport (pq) (f (a1,b1)) = f (a2, b2)
    := apd f (pq)


  let t :
    transport (pq) (f (a1,b1)) = (transport p (g a1), transport q (h b1))
    := transport_path_prod p q

  s = t ▪ r
:=
   p.induction λ _ =>
    q.induction λ _ => .refl
