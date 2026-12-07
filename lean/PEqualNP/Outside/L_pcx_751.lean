import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_751

open MvPolynomial
open PEqualNP.ProofComplexity
open scoped BigOperators

private abbrev V := Fin 11
private abbrev K := ZMod 3
private abbrev P := MvPolynomial V K
private abbrev E := V →₀ ℕ
private abbrev G : SimpleGraph V := genMycielski 5 2

private noncomputable def unit (u : V) : E := Finsupp.single u 1

private def endpoint (u v : V) : K := if u = v then 1 else 0

private def exponent (u i : V) : ℕ := if u = i then 1 else 0

private def triple (u v w : V) (i : V) : ℕ :=
  exponent u i + exponent v i + exponent w i

/-- Cubics are reduced to linear polynomials. A square times a distinct variable
    retains that variable for nonedges. A squarefree triple retains the negative
    of its isolated variable when the other two vertices form its only edge. -/
private def cubicWeight (d : V → ℕ) (i : V) : K :=
  if d i = 3 then 1
  else if d i ≠ 1 then 0
  else
    match (List.finRange 11).filter (fun j => decide (j ≠ i ∧ d j ≠ 0)) with
    | [j] => if G.Adj j i then 0 else 1
    | [j, k] => if G.Adj j k ∧ ¬ G.Adj j i ∧ ¬ G.Adj k i then -1 else 0
    | _ => 0

private theorem cubeWeight (u i : V) :
    cubicWeight (triple u u u) i = endpoint u i := by
  revert u i
  decide +kernel

private def edgeWeightOK (w : V) : Prop :=
  ∀ u v : V, G.Adj u v → ∀ i : V,
    cubicWeight (triple w u u) i + cubicWeight (triple w u v) i +
      cubicWeight (triple w v v) i = endpoint w i

private instance (w : V) : Decidable (edgeWeightOK w) := by
  unfold edgeWeightOK
  infer_instance

/-- The local cubic identities are checked separately for each multiplier. -/
private theorem edgeWeights (w : V) : edgeWeightOK w := by
  fin_cases w <;> decide +kernel

private def degree (d : E) : ℕ := d.sum (fun _ n => n)

private theorem tripleDegree (w u v : V) :
    degree (unit w + unit u + unit v) = 3 := by
  simp [degree, Finsupp.sum_fintype, unit, Finset.sum_add_distrib, Finsupp.single_apply]

private theorem triple_apply (w u v : V) :
    ⇑(unit w + unit u + unit v) = triple w u v := by
  funext i
  simp [unit, triple, exponent, Finsupp.single_apply]

private noncomputable def image (d : E) : P :=
  if degree d ≤ 2 then monomial d 1 else
    ∑ i : V, (cubicWeight d i) • (X i : P)

private noncomputable def reduce : P →ₗ[K] P :=
  (Finsupp.lsum K (fun d => LinearMap.toSpanSingleton K P (image d))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

private theorem reduceMonomial (d : E) (c : K) :
    reduce (monomial d c) = c • image d := by
  change Finsupp.lsum K (fun d => LinearMap.toSpanSingleton K P (image d))
    (Finsupp.single d c) = _
  simp

private theorem reduceSmall (p : P) (h : p.totalDegree ≤ 2) : reduce p = p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : degree d ≤ 2 := (le_totalDegree hd).trans h
  rw [reduceMonomial, image, ite_eq_left hd', smul_monomial, smul_eq_mul, mul_one]

private theorem reduceTriple (w u v : V) :
    reduce (X w * X u * X v) = ∑ i : V, cubicWeight (triple w u v) i • (X i : P) := by
  have expand : (X w * X u * X v : P) = monomial (unit w + unit u + unit v) 1 := by
    change monomial (unit w) 1 * monomial (unit u) 1 * monomial (unit v) 1 = _
    simp only [monomial_mul_monomial, mul_one]
  rw [expand, reduceMonomial, one_smul, image, tripleDegree, ite_eq_right (by decide), triple_apply]

private theorem endpointSum (w : V) :
    (∑ i : V, endpoint w i • (X i : P)) = X w := by
  simp [endpoint]

private theorem reduceX (w : V) : reduce (X w) = X w :=
  reduceSmall _ (by rw [totalDegree_X]; decide)

private theorem reduceField (w : V) : reduce ((X w : P) ^ 3 - X w) = 0 := by
  rw [map_sub, reduceX, pow_succ, pow_two, reduceTriple]
  simp_rw [cubeWeight]
  rw [endpointSum, sub_self]

private noncomputable def edge (u v : V) : P := X u ^ 2 + X u * X v + X v ^ 2 - 1

private theorem edge_eq (u v : V) : (X u - X v : P) ^ 2 - 1 = edge u v := by
  have h : (3 : P) = 0 := by exact CharP.cast_eq_zero P 3
  unfold edge
  linear_combination -(X u * X v) * h

private theorem reduceEdge (u v : V) : reduce (edge u v) = edge u v := by
  have hpow (x : V) : ((X x : P) ^ 2).totalDegree ≤ 2 := by simp
  have hmul : (X u * X v : P).totalDegree ≤ 2 := by
    simpa [totalDegree_X] using totalDegree_mul (X u : P) (X v)
  have hone : (1 : P).totalDegree ≤ 2 := by simp
  simp only [edge, map_add, map_sub, reduceSmall _ (hpow _), reduceSmall _ hmul,
    reduceSmall _ hone]

private theorem reduceMulEdge (w u v : V) (h : G.Adj u v) :
    reduce (X w * edge u v) = 0 := by
  have hexpand : X w * edge u v =
      (X w * X u * X u + X w * X u * X v + X w * X v * X v) - X w := by
    unfold edge
    ring
  rw [hexpand, map_sub, map_add, map_add, reduceTriple, reduceTriple, reduceTriple,
    reduceX, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← add_smul, edgeWeights w u v h]
  rw [endpointSum, sub_self]

private noncomputable def edges : Submodule K P :=
  Submodule.span K {p | ∃ u v : V, G.Adj u v ∧ p = edge u v}

private theorem reduceMulSpan (w : V) (p : P) (hp : p ∈ edges) :
    reduce (X w * p) = 0 := by
  unfold edges at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨u, v, huv, rfl⟩ := hp
      exact reduceMulEdge w u v huv
  | zero => simp
  | add p q _ _ hp hq => simp [mul_add, hp, hq]
  | smul a p _ hp => simp [hp]

/-- Reduced derivation lines lie in the span of the edge axioms. The strict
    degree rule permits multiplication only if the input is already reduced. -/
private theorem reduceDerivable {p : P}
    (h : PC3Derivable (color3System G) 3 p) : reduce p ∈ edges := by
  induction h with
  | ax hp _ =>
      rcases hp with ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩
      · rw [reduceField]
        exact edges.zero_mem
      · rw [edge_eq, reduceEdge]
        exact Submodule.subset_span ⟨u, v, huv, rfl⟩
  | zero => simp
  | add _ _ hp hq => simpa only [map_add] using edges.add_mem hp hq
  | smul c _ hp => simpa only [map_smul] using edges.smul_mem c hp
  | @mulX w p _ hdeg hp =>
      by_cases hz : p = 0
      · simp [hz]
      have hsmall : p.totalDegree ≤ 2 := by
        rw [totalDegree_mul_of_isDomain (X_ne_zero w) hz, totalDegree_X] at hdeg
        omega
      have hm := reduceMulSpan w (reduce p) hp
      rw [reduceSmall p hsmall] at hm
      rw [hm]
      exact edges.zero_mem

/-- A second linear functional separates the constant from the span of the edges. -/
private def lowWeight (d : V → ℕ) : K :=
  match (List.finRange 11).filter (fun i => decide (d i ≠ 0)) with
  | [] => 1
  | [u, v] => if G.Adj u v then 1 else 0
  | _ => 0

private noncomputable def evaluate : P →ₗ[K] K :=
  (Finsupp.lsum K (fun d : E => LinearMap.toSpanSingleton K K (lowWeight d))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

private theorem evaluateMonomial (d : E) :
    evaluate (monomial d 1) = lowWeight d := by
  change Finsupp.lsum K (fun d : E => LinearMap.toSpanSingleton K K (lowWeight d))
    (Finsupp.single d 1) = _
  simp

private theorem evaluateOne : evaluate 1 = 1 := by
  rw [one_def, evaluateMonomial]
  decide +kernel

private theorem squareWeight (u : V) :
    lowWeight (fun i => exponent u i + exponent u i) = 0 := by
  revert u
  decide +kernel

private theorem pairWeight (u v : V) (h : G.Adj u v) :
    lowWeight (fun i => exponent u i + exponent v i) = 1 := by
  revert u v
  decide +kernel

private theorem evaluateProduct (u v : V) :
    evaluate (X u * X v) = lowWeight (fun i => exponent u i + exponent v i) := by
  simp only [X, monomial_mul_monomial, mul_one, evaluateMonomial]
  congr 1
  funext i
  simp [exponent, Finsupp.single_apply]

private theorem evaluateEdge (u v : V) (h : G.Adj u v) : evaluate (edge u v) = 0 := by
  simp only [edge, map_sub, map_add, pow_two, evaluateProduct, squareWeight,
    pairWeight u v h, evaluateOne, zero_add, add_zero, sub_self]

private theorem evaluateSpan (p : P) (hp : p ∈ edges) : evaluate p = 0 := by
  unfold edges at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨u, v, huv, rfl⟩ := hp
      exact evaluateEdge u v huv
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq]
  | smul a p _ hp => simp [hp]

private theorem noRefutation : ¬ PC3Refutable (color3System G) 3 := by
  intro h
  have hm := reduceDerivable h
  rw [reduceSmall 1 (by simp)] at hm
  have he := evaluateSpan 1 hm
  rw [evaluateOne] at he
  exact one_ne_zero he

end PEqualNP.Outside.L_pcx_751

theorem PEqualNP.Outside.L_pcx_751 :
    ¬ PEqualNP.ProofComplexity.PC3Refutable
      (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 3 :=
  PEqualNP.Outside.L_pcx_751.noRefutation
