import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147859_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147859_aux

theorem PEqualNP.Outside.L_meta_147859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432345561375440895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147859_aux.witness, PEqualNP.Outside.L_meta_147859_aux.basis, by decide, ?_⟩
  decide +kernel
