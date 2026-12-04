import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139397_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139397_aux

theorem PEqualNP.Outside.L_meta_139397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818334744562688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139397_aux.witness, PEqualNP.Outside.L_meta_139397_aux.basis, by decide, ?_⟩
  decide +kernel
