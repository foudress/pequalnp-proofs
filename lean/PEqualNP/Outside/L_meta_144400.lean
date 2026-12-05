import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144400_aux

theorem PEqualNP.Outside.L_meta_144400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725158673580032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144400_aux.witness, PEqualNP.Outside.L_meta_144400_aux.basis, by decide, ?_⟩
  decide +kernel
