import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152073_aux

theorem PEqualNP.Outside.L_meta_152073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913582829616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152073_aux.witness, PEqualNP.Outside.L_meta_152073_aux.basis, by decide, ?_⟩
  decide +kernel
