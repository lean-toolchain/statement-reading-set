/-! String helpers returning `String` (stable across the String/Slice API changes). -/
namespace StatementReadingSet.Str
def drop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)
def take (s : String) (n : Nat) : String := String.ofList (s.toList.take n)
def dropRight (s : String) (n : Nat) : String := take s (s.length - n)
def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
def dropRightWhile (s : String) (p : Char → Bool) : String :=
  String.ofList (s.toList.reverse.dropWhile p).reverse
end StatementReadingSet.Str
