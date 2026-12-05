import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165428_aux

theorem PEqualNP.Outside.L_meta_165428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594437939199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165428_aux.witness, PEqualNP.Outside.L_meta_165428_aux.basis, by decide, ?_⟩
  decide +kernel
