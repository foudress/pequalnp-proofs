import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148392_aux

theorem PEqualNP.Outside.L_meta_148392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422255377073569791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148392_aux.witness, PEqualNP.Outside.L_meta_148392_aux.basis, by decide, ?_⟩
  decide +kernel
