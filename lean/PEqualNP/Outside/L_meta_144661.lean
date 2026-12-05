import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144661_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144661_aux

theorem PEqualNP.Outside.L_meta_144661 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742969902934698 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144661_aux.witness, PEqualNP.Outside.L_meta_144661_aux.basis, by decide, ?_⟩
  decide +kernel
