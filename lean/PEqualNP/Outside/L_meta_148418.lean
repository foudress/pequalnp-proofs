import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148418_aux

theorem PEqualNP.Outside.L_meta_148418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16711731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148418_aux.witness, PEqualNP.Outside.L_meta_148418_aux.basis, by decide, ?_⟩
  decide +kernel
