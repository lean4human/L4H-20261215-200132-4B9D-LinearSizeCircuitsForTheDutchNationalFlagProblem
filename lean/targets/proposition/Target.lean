import Mathlib.Data.List.Basic

def run474 (gs : List ((Fin 3 → Fin 3 → Fin 3) × ℕ × ℕ)) (out : List ℕ)
    (x : List (Fin 3)) : List (Fin 3) :=
  let v := gs.foldl (fun w g =>
    w ++ [g.1 (w.getD g.2.1 0) (w.getD g.2.2 0)]) x
  out.map (fun j => v.getD j 0)

def small474 (P : List (Fin 3) → Prop) (f : List (Fin 3) → List (Fin 3)) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, ∃ (gs : List ((Fin 3 → Fin 3 → Fin 3) × ℕ × ℕ)) (out : List ℕ),
    gs.length ≤ c * n ∧ out.length = n ∧
    ∀ x : List (Fin 3), x.length = n → P x → run474 gs out x = f x

def flag474 (x : List (Fin 3)) : List (Fin 3) :=
  List.replicate (x.count 0) 0 ++ List.replicate (x.count 1) 1 ++ List.replicate (x.count 2) 2

def wishpool_target_prop : Prop :=
  small474 (fun _ => True) flag474
