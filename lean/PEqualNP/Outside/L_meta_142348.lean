import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142348_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142348_aux

theorem PEqualNP.Outside.L_meta_142348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427602899106529075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_142348_aux.witness, PEqualNP.Outside.L_meta_142348_aux.basis, by decide, ?_⟩
  decide +kernel
