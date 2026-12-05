import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144036_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144036_aux

theorem PEqualNP.Outside.L_meta_144036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6052930259571987456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144036_aux.witness, PEqualNP.Outside.L_meta_144036_aux.basis, by decide, ?_⟩
  decide +kernel
