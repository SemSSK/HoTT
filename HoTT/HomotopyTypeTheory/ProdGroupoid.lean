import HoTT.HomotopyTypeTheory.HomotopyEquivalences

def prod_path_elim {A:Type u} {B:Type v} {x y: A×B} (p:x=y) :
  (x.fst = y.fst) × (x.snd = y.snd)
:= (Prod.fst ⋆ p, Prod.snd ⋆ p)

def prod_path_intro  {A:Type u} {B:Type v} {a a': A} {b b': B} :
  (a = a') × (b = b') -> (a,b) = (a',b')
:= λ (p, q) =>
  let C := λ x y _ => (b=b') -> (x,b) = (y,b')
  let c := λ x q => (x,.) ⋆ q
  ind_path C c a a' p q


private def prod_path_elim_intro_inverse {a a': A} {b b': B} :
  (prod_path_elim (x:=(a,b)) (y:=(a',b'))) ∘ (prod_path_intro) ~ id
:= λ (p,q) =>
    let C := λ (x y: A) (p:x=y) => (q:b=b')
      -> (prod_path_elim ∘ prod_path_intro) (p,q) = (p,q)
    let c: ∀x, C x x Path.refl := λ _ q =>
      let D := λ x y (q:x=y) => (prod_path_elim ∘ prod_path_intro) (Path.refl, q) = (Path.refl, q)
      let d := λ _ => Path.refl
      ind_path D d b b' q
    ind_path C c a a' p q

private def prod_path_intro_elim_inverse {x y: A×B}  :
  (prod_path_intro) ∘ (prod_path_elim (x:=x) (y:=y)) ~ id
:= λ p =>
    let C := λ _ _ p =>
       ((prod_path_intro) ∘ (prod_path_elim)) p = p
    let c := λ _ => Path.refl
    ind_path C c x y p



def path_prod_iff_prod_path {x y: A×B}: IsEquiv (prod_path_elim (x:=x) (y:=y))
:= let func := prod_path_elim
   let fqinv : QInv func := {
     inv := prod_path_intro
     proof_of_right_inv := prod_path_elim_intro_inverse
     proof_of_left_inv := prod_path_intro_elim_inverse (x:=x) (y:=y)
   }
   fqinv.into_IsEquiv



def prod_map_in_naturality {Z: Type u}
  {A : Z -> Type v} {B: Z -> Type k}
  {z w: Z}
  {p: z=w}
  {x: (A z)×(B z)} :
  let P z := A z × B z
  transport (P := P) p x = (transport p x.fst, transport p x.snd)
:= let D := λ z _ p =>
    (x: (A z)×(B z)) ->
    transport (P:= λx => (A x)×(B x)) p x = (transport p x.fst, transport p x.snd)
   let d := λ _ _  => Path.refl
   ind_path D d z w p x


def prod_map_out_naturality
  {g: A -> A'}
  {h: B -> B'}
  (x y: A×B)
  (p1: x.fst = y.fst) (p2: x.snd = y.snd) :
  let f (x:A×B) := (g x.fst, h x.snd)
  f ⋆ prod_path_intro (p1,p2) = prod_path_intro (g⋆p1,h⋆p2)
:=
  let f := λ (x) => (g x.fst, h x.snd)
  match x, y with
  | (a,b), (a_1,b_1) =>

    let C := λ a a_1 (p:a=a_1) => (q: b=b_1) ->
     f ⋆ prod_path_intro (p,q)
      = prod_path_intro (g⋆p,h⋆q)

    let c : ∀x, C x x Path.refl :=
      λ _ q =>

      let D := λ b b_1 (q:b=b_1) =>
        f ⋆ prod_path_intro (Path.refl,q)
        = prod_path_intro (g⋆Path.refl,h⋆q)

      ind_path D (λ _ => Path.refl) b b_1 q

    ind_path C c a a_1 p1 p2
