import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148384_aux

theorem PEqualNP.Outside.L_meta_148384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463114128851199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148384_aux.witness, PEqualNP.Outside.L_meta_148384_aux.basis, by decide, ?_⟩
  decide +kernel
