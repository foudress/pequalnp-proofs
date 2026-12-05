import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149028_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149028_aux

theorem PEqualNP.Outside.L_meta_149028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374914082856828672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149028_aux.witness, PEqualNP.Outside.L_meta_149028_aux.basis, by decide, ?_⟩
  decide +kernel
