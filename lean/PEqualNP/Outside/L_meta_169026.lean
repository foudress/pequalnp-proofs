import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169026_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169026_aux

theorem PEqualNP.Outside.L_meta_169026 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779556084736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169026_aux.witness, PEqualNP.Outside.L_meta_169026_aux.basis, by decide, ?_⟩
  decide +kernel
