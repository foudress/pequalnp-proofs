import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144672_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [0, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144672_aux

theorem PEqualNP.Outside.L_meta_144672 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13473286821273844474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144672_aux.witness, PEqualNP.Outside.L_meta_144672_aux.basis, by decide, ?_⟩
  decide +kernel
