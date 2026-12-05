import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142264_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142264_aux

theorem PEqualNP.Outside.L_meta_142264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735184056320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142264_aux.witness, PEqualNP.Outside.L_meta_142264_aux.basis, by decide, ?_⟩
  decide +kernel
