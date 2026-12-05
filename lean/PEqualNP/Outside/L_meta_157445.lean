import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157445_aux

theorem PEqualNP.Outside.L_meta_157445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709355000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157445_aux.witness, PEqualNP.Outside.L_meta_157445_aux.basis, by decide, ?_⟩
  decide +kernel
