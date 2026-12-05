import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144820_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144820_aux

theorem PEqualNP.Outside.L_meta_144820 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489331140917460991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144820_aux.witness, PEqualNP.Outside.L_meta_144820_aux.basis, by decide, ?_⟩
  decide +kernel
