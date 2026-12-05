import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157257_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157257_aux

theorem PEqualNP.Outside.L_meta_157257 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881323754710892544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157257_aux.witness, PEqualNP.Outside.L_meta_157257_aux.basis, by decide, ?_⟩
  decide +kernel
