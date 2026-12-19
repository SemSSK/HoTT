import HoTT.HomotopyTypeTheory.TypeEquivalences

def Nat.zero_add_right_path {m: Nat} : m + 0 = m
:= Path.refl



def Nat.zero_add_left_path {n: Nat} : 0 + n = n
:= match n with
  | 0 => Path.refl
  | _+1 =>  Nat.succ ⋆ (Nat.zero_add_left_path)

def Nat.succ_add_right_path {n m: Nat} : n + m.succ = (n + m).succ
:= Path.refl

def Nat.succ_add_left_path {n m: Nat} : n.succ + m = (n + m).succ
:= match m with
  | 0 => Path.refl
  | _+1 => Nat.succ ⋆ (Nat.succ_add_left_path)

def Nat.add_assoc_path {n m k: Nat} : n + (m + k) = n + m + k
:= match k with
 | 0 => Path.refl
 | _ + 1 => Nat.succ ⋆ (Nat.add_assoc_path)


def Nat.add_comm_path {n m: Nat}: n + m = m + n
:= match m with
  | 0 => Nat.zero_add_left_path.symm
  | m' + 1 =>
    let step0 : (n+m').succ = (m'+ n).succ := Nat.succ ⋆ (Nat.add_comm_path)
    step0 ▪ (Nat.succ_add_left_path.symm)


def Nat.add_const_right_path {n m c: Nat} : n = m -> n + c = m + c
:= let C := λ n m _ => n + c = m + c
   let c := λ _ => Path.refl
   ind_path C c n m

def Nat.add_const_left_path {n m c: Nat} (p: n = m) : c + n = c + m
:= let C := λ n m _ => c + n = c + m
   let c := λ _ => Path.refl
   ind_path C c n m p

def Nat.path_add_conc {n m l k: Nat} (p: n = m) (q: l = k) : n + l = m + k
:= let C := λ n m _ =>  l = k -> n + l = m + k
  let c := λ _ q => add_const_left_path (p:=q)
  ind_path C c n m p q


def Nat.mul_zero_right_path {n: Nat}: n * 0 = 0
:= Path.refl

def Nat.mul_zero_left_path {n: Nat}: 0 * n = 0
:= match n with
  | 0 => Path.refl
  | _ + 1 => (. + 0) ⋆ mul_zero_left_path

def Nat.mul_one_right_path {n: Nat}: n * 1 = n
:= match n with
 | 0 => Path.refl
 | n' + 1 => ((. + n' + 1) ⋆ (@mul_zero_right_path n')) ▪ (@Nat.zero_add_left_path (n' + 1))

def Nat.mul_one_left_path {n: Nat}: 1 * n = n
:= match n with
 | 0 => Path.refl
 | _ + 1 => (. + 1) ⋆ mul_one_left_path

def Nat.mul_succ_path {n m: Nat} : n * m.succ = n * m + n
:= Path.refl



def Nat.succ_mul_path {n m: Nat} : n.succ * m =  n * m + m
:= match m with
  | 0 => Path.refl
  | m' + 1 =>
      let step0 : (n.succ * m' + n).succ = ((n * m' + m') + n).succ
        := Nat.succ ⋆ (. + n) ⋆ succ_mul_path
      let step1 : ((n * m' + m') + n).succ = (n * m' + (m' + n)).succ
        := Nat.succ ⋆ add_assoc_path.symm
      let step2 : n * m' + (m' + n).succ = n * m' + (m'.succ + n)
        := (n * m' + .) ⋆ Nat.succ_add_left_path.symm
      let step3 : n * m' + (m'.succ + n) = n * m' + (n + m'.succ)
        := (n * m' + .) ⋆ add_comm_path
      let step4 : n * m' + (n + m'.succ) = (n * m' + n) + m'.succ
        := add_assoc_path

      step0 ▪
      step1 ▪
      step2 ▪
      step3 ▪
      step4

def Nat.mul_comm_path {n m: Nat} : n * m = m * n
:= match m with
  | 0 => mul_zero_left_path.symm
  | m' + 1 =>

    let step0 : n * m' + n = m' * n + n
      :=  (.+n) ⋆ mul_comm_path
    let step1 : m' * n + n = m'.succ * n
      := succ_mul_path.symm

    step0 ▪ step1


def Nat.mul_add_dist_path {n m k: Nat} : n * (m + k) = n*m + n*k
:= match n with
  | 0 =>
    let step0 : 0 * (m + k) = 0
      := Nat.mul_zero_left_path

    let step1 : 0 = 0*k
      := mul_zero_left_path.symm

    let step2 : 0*k = 0*m + 0*k
      := Nat.zero_add_left_path.symm ▪
        (. + 0*k) ⋆ Nat.mul_zero_left_path.symm

    step0 ▪
    step1 ▪
    step2

  | n' + 1 =>
    let step0 : (n'+1) * (m + k) = n' * (m+k) + m+k
      := Nat.succ_mul_path ▪ Nat.add_assoc_path
    let step1 : n' * (m+k) + m + k = n' * m + n' * k + m + k
      := (. + m + k) ⋆ Nat.mul_add_dist_path
    let step2 : n' * m + n' * k + m + k = n' * m + (n' * k + m) + k
      := (. + k) ⋆ add_assoc_path.symm
    let step3 : n' * m + (n' * k + m) + k =  n' * m + (m + n' * k) + k
      := (n' * m + . + k) ⋆ (Nat.add_comm_path )
    let step4 : n' * m + (m + n' * k) + k  = (n' * m + m) + (n' * k + k)
      := (. + k) ⋆ Nat.add_assoc_path
        |>.trans Nat.add_assoc_path.symm
    let step5 :  (n' * m + m) + (n' * k + k) = n'.succ * m + (n' * k + k)
      := (. + (n' * k + k)) ⋆ Nat.succ_mul_path.symm
    let step6 :  n'.succ * m + (n' * k + k) = n'.succ * m + n'.succ * k
      := (n'.succ * m + .) ⋆ Nat.succ_mul_path.symm

    step0 ▪ step1 ▪ step2 ▪ step3 ▪ step4 ▪ step5 ▪ step6


def Nat.add_mul_dist_path {n m k: Nat} : (n + m) * k = n*k + m*k
:=
  let step0 : (n + m) * k = k * (n + m)
    := mul_comm_path
  let step1 : k * (n + m) = k*n + k*m
    := Nat.mul_add_dist_path
  let step2 : k*n + k*m = n*k + m*k
    := Nat.path_add_conc (Nat.mul_comm_path) (Nat.mul_comm_path)
  step0 ▪ step1 ▪ step2
