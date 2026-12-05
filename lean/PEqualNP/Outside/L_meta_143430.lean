import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143430_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143430_aux

theorem PEqualNP.Outside.L_meta_143430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8644509914514290679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143430_aux.witness, PEqualNP.Outside.L_meta_143430_aux.basis, by decide, ?_⟩
  decide +kernel
