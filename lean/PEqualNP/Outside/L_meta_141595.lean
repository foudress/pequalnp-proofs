import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141595_aux

theorem PEqualNP.Outside.L_meta_141595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269307520404672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141595_aux.witness, PEqualNP.Outside.L_meta_141595_aux.basis, by decide, ?_⟩
  decide +kernel
