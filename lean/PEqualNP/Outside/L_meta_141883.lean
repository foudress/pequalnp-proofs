import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141883_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141883_aux

theorem PEqualNP.Outside.L_meta_141883 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027742735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141883_aux.witness, PEqualNP.Outside.L_meta_141883_aux.basis, by decide, ?_⟩
  decide +kernel
