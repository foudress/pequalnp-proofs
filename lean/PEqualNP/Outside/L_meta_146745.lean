import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146745_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146745_aux

theorem PEqualNP.Outside.L_meta_146745 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289225144567311018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146745_aux.witness, PEqualNP.Outside.L_meta_146745_aux.basis, by decide, ?_⟩
  decide +kernel
