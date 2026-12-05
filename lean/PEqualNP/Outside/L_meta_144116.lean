import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144116_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144116_aux

theorem PEqualNP.Outside.L_meta_144116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (53807350296816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144116_aux.witness, PEqualNP.Outside.L_meta_144116_aux.basis, by decide, ?_⟩
  decide +kernel
