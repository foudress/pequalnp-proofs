import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148742_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148742_aux

theorem PEqualNP.Outside.L_meta_148742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374956229370901845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148742_aux.witness, PEqualNP.Outside.L_meta_148742_aux.basis, by decide, ?_⟩
  decide +kernel
