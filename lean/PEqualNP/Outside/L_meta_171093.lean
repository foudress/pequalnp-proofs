import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171093_aux

theorem PEqualNP.Outside.L_meta_171093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4553139224331681792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171093_aux.witness, PEqualNP.Outside.L_meta_171093_aux.basis, by decide, ?_⟩
  decide +kernel
