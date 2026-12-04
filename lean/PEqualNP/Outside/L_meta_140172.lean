import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140172_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140172_aux

theorem PEqualNP.Outside.L_meta_140172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395830107471820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140172_aux.witness, PEqualNP.Outside.L_meta_140172_aux.basis, by decide, ?_⟩
  decide +kernel
