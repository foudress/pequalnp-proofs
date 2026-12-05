import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [9, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160396_aux

theorem PEqualNP.Outside.L_meta_160396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18139367535365827242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_160396_aux.witness, PEqualNP.Outside.L_meta_160396_aux.basis, by decide, ?_⟩
  decide +kernel
