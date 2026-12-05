import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157929_aux

theorem PEqualNP.Outside.L_meta_157929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3399936244479623168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157929_aux.witness, PEqualNP.Outside.L_meta_157929_aux.basis, by decide, ?_⟩
  decide +kernel
