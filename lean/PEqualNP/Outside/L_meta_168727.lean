import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168727_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168727_aux

theorem PEqualNP.Outside.L_meta_168727 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681792512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_168727_aux.witness, PEqualNP.Outside.L_meta_168727_aux.basis, by decide, ?_⟩
  decide +kernel
