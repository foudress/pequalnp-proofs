import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140808_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140808_aux

theorem PEqualNP.Outside.L_meta_140808 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446690266359254799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140808_aux.witness, PEqualNP.Outside.L_meta_140808_aux.basis, by decide, ?_⟩
  decide +kernel
