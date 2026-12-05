import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147862_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147862_aux

theorem PEqualNP.Outside.L_meta_147862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835198792770519040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147862_aux.witness, PEqualNP.Outside.L_meta_147862_aux.basis, by decide, ?_⟩
  decide +kernel
