import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145135_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145135_aux

theorem PEqualNP.Outside.L_meta_145135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259541571362095104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145135_aux.witness, PEqualNP.Outside.L_meta_145135_aux.basis, by decide, ?_⟩
  decide +kernel
