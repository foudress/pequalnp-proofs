import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140746_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140746_aux

theorem PEqualNP.Outside.L_meta_140746 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (900770606297919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140746_aux.witness, PEqualNP.Outside.L_meta_140746_aux.basis, by decide, ?_⟩
  decide +kernel
