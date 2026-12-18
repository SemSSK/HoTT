import HoTT.HomotopyTypeTheory.PathGroupoid


-- Functions are functors
def ap (f: A -> B) : (x = y) -> f x = f y
:= let C  := λ x y _ => f x = f y;
   let c := λ _ => Path.refl;
   ind_path C c x y



infixr:80 " ⋆ " => ap


def ap_dist_on_path_trans {f: A -> B} {x y z : A} :
  (p: x = y) -> (q: y = z) ->
  f ⋆ (p ▪ q) = (f ⋆ p) ▪ f ⋆ q
:= let C := λ _ y p => (q: y = z) ->
  f ⋆ (p ▪ q) = (f ⋆ p) ▪ f ⋆ q
  let c := λ _ _ => Path.refl
  ind_path C c x y

def ap_symm_eq_symm_ap {f: A -> B} {x y : A} :
  (p: x = y) ->
  f ⋆ p.symm = (f ⋆ p).symm
:= let C := λ _ _ p => (f ⋆ p.symm) = (f ⋆ p).symm
  let c := λ _ => Path.refl
  ind_path C c x y

def ap_on_ap_eq_ap_on_compose  {f: A -> B} {g: B -> A} {x y : A} :
  (p: x = y) ->
  g ⋆ f ⋆ p = (g ∘ f) ⋆ p
:= let C := λ _ _ p => g ⋆ f ⋆ p = (g ∘ f) ⋆ p
  let c := λ _ => Path.refl
  ind_path C c x y

def ap_id_idempotent {x y : A}:
 (p: x = y) ->
 id ⋆ p = p
:= let C := λ _ _ p => id ⋆ p = p
  let c := λ _ => Path.refl
  ind_path C c x y


def Path.trans_symm {x y z: A} {p: x=y} {q:y=z} {r:x=z} {ℙ : p ▪ q = r}
: p = r ▪ q.symm
:= let step0 : (p ▪ q) ▪ q.symm = r ▪ q.symm := (. ▪ q.symm) ⋆ ℙ
   let step1 : (p ▪ q) ▪ q.symm = p :=
    Path.trans_assoc ▪ Path.trans_p_psymm
  step1.symm ▪ step0



def Path.mac_lane_associativity_pentagon {a b c d e: A}
{p: a=b} {q: b=c} {r: c=d} {s:d=e} :
  ((p ▪ q) ▪ r) ▪ s = (p ▪ q) ▪ (r ▪ s)
  × (p ▪ q) ▪ (r ▪ s) = p ▪ q ▪ r ▪ s
  × p ▪ q ▪ r ▪ s = p ▪ ((q ▪ r) ▪ s)
  × p ▪ ((q ▪ r) ▪ s) = (p ▪ (q ▪ r)) ▪ s
  × (p ▪ (q ▪ r)) ▪ s = ((p ▪ q) ▪ r) ▪ s
:= (
  Path.trans_assoc,
  Path.trans_assoc,
  (p ▪ .) ⋆ Path.trans_assoc.symm,
  Path.trans_assoc.symm,
  (. ▪ s) ⋆ Path.trans_assoc.symm,
)
