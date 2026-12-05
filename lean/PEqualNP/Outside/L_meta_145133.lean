import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145133_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [3, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145133_aux

theorem PEqualNP.Outside.L_meta_145133 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176471616299136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_145133_aux.witness, PEqualNP.Outside.L_meta_145133_aux.basis, by decide, ?_⟩
  decide +kernel
