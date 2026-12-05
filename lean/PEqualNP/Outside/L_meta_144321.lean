import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144321_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144321_aux

theorem PEqualNP.Outside.L_meta_144321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (263882790666240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144321_aux.witness, PEqualNP.Outside.L_meta_144321_aux.basis, by decide, ?_⟩
  decide +kernel
