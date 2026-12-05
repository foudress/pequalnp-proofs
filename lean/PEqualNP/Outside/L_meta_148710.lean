import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148710_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148710_aux

theorem PEqualNP.Outside.L_meta_148710 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361642580650029552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148710_aux.witness, PEqualNP.Outside.L_meta_148710_aux.basis, by decide, ?_⟩
  decide +kernel
