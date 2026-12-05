import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145187_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145187_aux

theorem PEqualNP.Outside.L_meta_145187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229719105609201904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145187_aux.witness, PEqualNP.Outside.L_meta_145187_aux.basis, by decide, ?_⟩
  decide +kernel
