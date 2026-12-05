import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158748_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158748_aux

theorem PEqualNP.Outside.L_meta_158748 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254960537947340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158748_aux.witness, PEqualNP.Outside.L_meta_158748_aux.basis, by decide, ?_⟩
  decide +kernel
